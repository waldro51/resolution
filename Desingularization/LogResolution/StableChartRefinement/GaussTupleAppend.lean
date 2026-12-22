module

public import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinExtension
public import Desingularization.LogResolution.StableChartRefinement.UnitBallPowerSeries
public import Desingularization.LogResolution.StableChartRefinement.AppendExponents

@[expose] public section

section GaussTupleEvaluation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GaussNormEvaluation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_le_norm_eval₂_of_isGaussTuple (R : Subalgebra k Ω) (M : IntermediateField k Ω) {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) M.val b 1) (Q : R →ₐ[k] Ω) (hQM : ∀ f, Q f ∈ M) (p : MvPolynomial (Fin N) R)
    (d : Fin N →₀ ℕ) : ‖Q (p.coeff d)‖ ≤ ‖eval₂ (Q : R →+* Ω) b p‖ := by
  let ι : R →+* M := (Q : R →+* Ω).codRestrict M.toSubfield fun f => hQM f
  have h := hb.2 (MvPolynomial.map ι p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e : (M.val : M →+* Ω).comp ι = (Q : R →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have h' : ‖Q (p.coeff d)‖₊ ≤ ‖eval₂ (Q : R →+* Ω) b p‖₊ := h
  exact_mod_cast h'

theorem norm_prod_pow_eq_one {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i, b i ^ d i‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hb i, one_pow]

theorem norm_eval₂_le_one_of_norm_coeff_le_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ ≤ 1) : ‖eval₂ Q b p‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]; exact h d

theorem norm_eval₂_lt_one_of_norm_coeff_lt_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ < 1) : ‖eval₂ Q b p‖ < 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]; exact h d

theorem norm_eq_one_of_isGaussTuple {K : IntermediateField k Ω} {Q : K →ₐ[k] Ω} {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) Q b 1) (i : Fin N) : ‖b i‖ = 1 := by
  have h := hb.1 i
  have h2 : ‖b i‖₊ = 1 := h
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2
  simpa using this

end Desingularization.LogResolution.PushedBall.GaussNormEvaluation

end GaussTupleEvaluation

section GaussTupleUnderIsometry

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}
open Desingularization.LogResolution.PushedBall.GaussNormEvaluation

theorem exists_algHom_centerSubalgebraAdjoin_of_isometric (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, ‖Q f‖ = ‖(f : Ω)‖) (M : IntermediateField k Ω) (hQM : ∀ f, Q f ∈ M)
    {b : Fin N → Ω} (hb : IsGaussTuple (normValuation Ω) M.val b 1) :
    ∃ π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω, (∀ f : C.R, π (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f) = Q f) ∧
      (∀ l (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a l → π f = b l) ∧
      ∀ f : centerSubalgebraSupAdjoin C a, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := by
  classical
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_centerRing C hf
  have hb1 : ∀ i, ‖b i‖ = 1 := norm_eq_one_of_isGaussTuple hb
  have ha1 : ∀ i, ‖a i‖ = 1 := norm_eq_one_of_isGaussTuple hGa
  have hR1 : ∀ f : C.R, ‖(f : Ω)‖ ≤ 1 := fun f => RingFormIffBallForm.norm_le_one_of_mem_centerRing C f.2
  have hQ1 : ∀ f : C.R, ‖Q f‖ ≤ 1 := fun f => (hQ f).trans_le (hR1 f)
  let φ := MonomialElements.pointOnAdjoin C.R hRL hGa Q b
  have key : ∀ p : MvPolynomial (Fin N) C.R, ‖eval₂ (Q : C.R →+* Ω) b p‖ ≤ 1 ∧
      (‖MonomialElements.evalAt C.R a p‖ < 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ < 1) ∧
      (‖MonomialElements.evalAt C.R a p‖ = 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ = 1) := by
    intro p
    have hle := norm_eval₂_le_one_of_norm_coeff_le_one hb1 (Q : C.R →+* Ω) p fun d => hQ1 _
    have hc : ∀ d, ‖((p.coeff d : C.R) : Ω)‖ ≤ ‖MonomialElements.evalAt C.R a p‖ := fun d => by
      have h := MonomialElements.nnnorm_coeff_le_of_isGaussTuple C.R hRL hGa p d
      rw [← MonomialElements.evalAt_apply] at h
      exact_mod_cast h
    refine ⟨hle, fun hlt => norm_eval₂_lt_one_of_norm_coeff_lt_one hb1 _ p fun d => (hQ _).trans_lt ((hc d).trans_lt hlt), fun he => ?_⟩
    refine le_antisymm hle ?_
    by_cases hd : ∃ d, ‖((p.coeff d : C.R) : Ω)‖ = 1
    · obtain ⟨d, hd⟩ := hd
      have := norm_coeff_le_norm_eval₂_of_isGaussTuple C.R M hb Q hQM p d
      rw [(hQ _).trans hd] at this
      exact this
    · simp only [not_exists] at hd
      have : ‖MonomialElements.evalAt C.R a p‖ < 1 := by
        rw [MonomialElements.evalAt_apply]
        exact norm_eval₂_lt_one_of_norm_coeff_lt_one ha1 _ p fun d => lt_of_le_of_ne (hR1 _) (hd d)
      exact absurd he this.ne
  have hφB : ∀ g : B, ‖φ g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖φ g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖φ g‖ = 1) := by
    intro g
    obtain ⟨p, hp⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b g p hp, hp]
    exact key p
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h1' : ‖(h : Ω)‖ = 1 := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa using this
    have := (hφB h).2.2 h1'
    rw [e, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin k (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨φ', fun f => ?_, fun l f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f =
        Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b _ (MvPolynomial.C f) (by simp [MonomialElements.evalAt_apply])]
    simp
  · have e : f = Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨a l, haB l⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hGa Q b _ (MvPolynomial.X l) (by simp [MonomialElements.evalAt_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    have h1' : ‖h‖ = 1 := by
      have h2 : ‖h‖₊ = 1 := h1
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2; simpa using this
    have h0 : h ≠ 0 := by rintro rfl; simp at h1'
    have e : f * Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨h, hh⟩ = Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B) ⟨g, hg⟩ :=
      Subtype.ext (by
        change (f : Ω) * h = g
        rw [hf, div_mul_cancel₀ _ h0])
    have e2 := congrArg φ' e
    rw [map_mul, hφ', hφ'] at e2
    have hn := (hφB ⟨h, hh⟩).2.2 h1'
    have hfn : ‖φ' f‖ = ‖φ ⟨g, hg⟩‖ := by
      have := congrArg norm e2
      rw [norm_mul, hn, mul_one] at this
      exact this
    rw [hfn]
    refine ⟨(hφB ⟨g, hg⟩).1, fun hlt => (hφB ⟨g, hg⟩).2.1 ?_⟩
    rw [hf, norm_div, h1', div_one] at hlt
    exact hlt

theorem exists_common_denominator {A : Type u} [CommRing A] (ev : A →+* Ω) (F : Set Ω)
    (hfr : ∀ f ∈ F, ∃ g h, ev h ≠ 0 ∧ f = ev g / ev h) {ι : Type*} (S : Finset ι) (c : ι → Ω)
    (hc : ∀ i ∈ S, c i ∈ F) : ∃ h, ev h ≠ 0 ∧ ∀ i ∈ S, ∃ g, c i * ev h = ev g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i S hi ih =>
    obtain ⟨h, hh, H⟩ := ih fun l hl => hc l (Finset.mem_insert_of_mem hl)
    obtain ⟨g₀, h₀, hh₀, e⟩ := hfr _ (hc i (Finset.mem_insert_self _ _))
    refine ⟨h * h₀, by simp [hh, hh₀], fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · refine ⟨g₀ * h, ?_⟩
      rw [e, map_mul, map_mul]
      field_simp
    · obtain ⟨g, hg⟩ := H l hl
      exact ⟨g * h₀, by rw [map_mul, map_mul, ← mul_assoc, hg]⟩

theorem isGaussTuple_of_ring {A : Type u} [CommRing A] (ev : A →+* Ω) (F : IntermediateField k Ω)
    (hfr : ∀ f ∈ F, ∃ g h, ev h ≠ 0 ∧ f = ev g / ev h) {e : ℕ} (x : Fin e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hG : ∀ (q : MvPolynomial (Fin e) A) d, ‖ev (q.coeff d)‖ ≤ ‖eval₂ ev x q‖) :
    IsGaussTuple (normValuation Ω) F.val x 1 := by
  classical
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · have h1 := hG (X i) (Finsupp.single i 1)
    rw [coeff_X, eval₂_X, if_pos rfl, map_one, norm_one] at h1
    have h2 : ‖x i‖ = 1 := le_antisymm (hx i) h1
    show ‖x i‖₊ = 1
    exact NNReal.eq (by simpa using h2)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    obtain ⟨h, hh, H⟩ := exists_common_denominator ev (F : Set Ω) hfr p.support (fun d => ((p.coeff d : F) : Ω))
      (fun d _ => (p.coeff d).2)
    choose! g hg using H
    set q : MvPolynomial (Fin e) A := ∑ d ∈ p.support, monomial d (g d) with hqd
    have hq : ∀ d, ev (q.coeff d) = ((p.coeff d : F) : Ω) * ev h := by
      intro d
      by_cases hd : d ∈ p.support
      · rw [hg d hd]
        simp [hqd, coeff_sum, coeff_monomial, hd]
      · have h0 : p.coeff d = 0 := notMem_support_iff.1 hd
        simp [hqd, coeff_sum, coeff_monomial, hd, h0]
    have he : eval₂ ev x q = eval₂ (F.val : F →+* Ω) x p * ev h := by
      rw [eval₂_eq' (F.val : F →+* Ω) x p, Finset.sum_mul]
      simp only [hqd, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← hg d hd]
      simp only [RingHom.coe_coe, coe_val]
      ring
    have h3 := hG q d
    rw [hq, he, norm_mul, norm_mul] at h3
    have h4 := le_of_mul_le_mul_right h3 (norm_pos_iff.2 hh)
    show ‖((p.coeff d : F) : Ω)‖₊ ≤ ‖eval₂ (F.val : F →+* Ω) x p‖₊
    exact_mod_cast h4

theorem isGaussTuple_map_of_isometry (F : IntermediateField k Ω) {N : ℕ} {x : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val x r) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    IsGaussTuple (normValuation Ω) (F.map (j : Ω →ₐ[k] Ω)).val (fun i => j (x i)) r := by
  have hw : ∀ z, normValuation Ω (j z) = normValuation Ω z := fun z => by
    show ‖j z‖₊ = ‖z‖₊
    exact NNReal.coe_injective (by simpa using hj z)
  refine ⟨fun i => by rw [hw]; exact hG.1 i, fun p d => ?_⟩
  let e : F ≃ₐ[k] F.map (j : Ω →ₐ[k] Ω) := IntermediateField.equivMap F (j : Ω →ₐ[k] Ω)
  have h := hG.2 (MvPolynomial.map (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F) p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e1 : ∀ y : F.map (j : Ω →ₐ[k] Ω), (y : Ω) = j ((e.symm y : F) : Ω) := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y]
    rfl
  have e2 : MvPolynomial.eval₂ ((F.map (j : Ω →ₐ[k] Ω)).val : F.map (j : Ω →ₐ[k] Ω) →+* Ω) (fun i => j (x i)) p =
      j (MvPolynomial.eval₂ ((F.val : F →+* Ω).comp (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F)) x p) := by
    have h4 : ((F.map (j : Ω →ₐ[k] Ω)).val : F.map (j : Ω →ₐ[k] Ω) →+* Ω) =
        ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp ((F.val : F →+* Ω).comp (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F)) :=
      RingHom.ext fun y => e1 y
    rw [h4]
    exact (MvPolynomial.eval₂_comp_left _ _ _ _).symm
  rw [e2, hw]
  have e3 : (F.map (j : Ω →ₐ[k] Ω)).val (p.coeff d) = j (F.val (e.symm (p.coeff d))) := e1 _
  rw [e3, hw]
  exact h

theorem exists_eq_div_of_le_adjoin_range {A : Type u} [CommRing A] [Algebra k A] (ev : A →ₐ[k] Ω) (F : IntermediateField k Ω)
    (hF : F ≤ IntermediateField.adjoin k (Set.range ev)) :
    ∀ f ∈ F, ∃ g h, (ev : A →+* Ω) h ≠ 0 ∧ f = (ev : A →+* Ω) g / (ev : A →+* Ω) h := by
  intro f hf
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hF hf)
  have hle : Algebra.adjoin k (Set.range ev) ≤ ev.range :=
    Algebra.adjoin_le (by rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  obtain ⟨g, rfl⟩ := hle hr
  obtain ⟨h, rfl⟩ := hle hs
  by_cases h0 : ev h = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨g, h, h0, rfl⟩

theorem forall_apply_mem_of_adjoinTuple {F : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (φ : adjoinTuple F b →ₐ[k] Ω)
    (M : IntermediateField k Ω) (hF : ∀ (f : F) (f' : adjoinTuple F b), (f : Ω) = f' → φ f' ∈ M)
    (hb : ∀ i (f' : adjoinTuple F b), (f' : Ω) = b i → φ f' ∈ M) : ∀ x, φ x ∈ M := by
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin F (Set.range b)) (h' : x ∈ adjoinTuple F b), φ ⟨x, h'⟩ ∈ M := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro h'; obtain ⟨i, rfl⟩ := hx
      exact hb i _ rfl
    | algebraMap x =>
      intro h'; exact hF x _ rfl
    | add x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x + y, h'⟩ : adjoinTuple F b) = ⟨x, MonomialElements.mem_adjoinTuple_iff.2 hx⟩ + ⟨y, MonomialElements.mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_add]; exact add_mem (ihx _) (ihy _)
    | inv x hx ih =>
      intro h'
      have e : (⟨x⁻¹, h'⟩ : adjoinTuple F b) = (⟨x, MonomialElements.mem_adjoinTuple_iff.2 hx⟩ : adjoinTuple F b)⁻¹ := rfl
      rw [e, map_inv₀]; exact inv_mem (ih _)
    | mul x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x * y, h'⟩ : adjoinTuple F b) = ⟨x, MonomialElements.mem_adjoinTuple_iff.2 hx⟩ * ⟨y, MonomialElements.mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_mul]; exact mul_mem (ihx _) (ihy _)
  intro x
  exact key x (MonomialElements.mem_adjoinTuple_iff.1 x.2) x.2

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GaussTupleUnderIsometry

section GaussTupleAppend

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem isGaussTuple_append_familyParams (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have h1 : a i ∈ adjoinTuple K a := (le_sup_right : _ ≤ adjoinTuple K a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
      exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
        ((le_sup_left : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))) h1)
    | right i =>
      rw [Fin.append_right]
      have h1 : Y.c i ∈ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
        (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
          (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd 1 (Fin.natAdd X.e i), by rw [Fin.append_right, Fin.append_right]⟩)
      exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange) h1
  exact MonomialElements.isGaussTuple_of_le (MonomialElements.fieldRange_le_adjoinTuple Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (MonomialElements.isGaussTuple_adjoinTuple_swap Y.gauss₁ (MonomialElements.isGaussTuple_of_le hle Z.gauss))

variable {Z : GaussExtension Y}

theorem adjoinTuple_map_le_adjoin_range_evalThroughPoint (j : Ω ≃ₐ[k] Ω) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) P) :
    adjoinTuple (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)) a ≤
      IntermediateField.adjoin k (Set.range (MonomialElements.evalThroughPoint P.1 P.2)) := by
  set Mf := IntermediateField.adjoin k (Set.range (MonomialElements.evalThroughPoint P.1 P.2)) with hMf
  have memC : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f ∈ Mf := fun f =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.C f, by simp [MonomialElements.evalThroughPoint_apply]⟩
  have memX : ∀ i, P.2 i ∈ Mf := fun i =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.X i, by simp [MonomialElements.evalThroughPoint_apply]⟩
  have hvars : ∀ i, j (allGaussVars Z i) = P.2 i := fun i => hP.2 i ⟨allGaussVars Z i, variables_mem_centerSubalgebraAdjoin Z i⟩ rfl
  have jQ : ∀ g (hgR : g ∈ X.C₁.R) (hgu : g ∈ adjoinTuple K ![Y.u]), j (Y.Q ⟨g, hgu⟩) ∈ Mf := by
    intro g hgR hgu
    have h3 : g ∈ X.C₃.R := centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X hgR)
    have l := hP.1.1 ⟨g, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hgR⟩ ⟨_, centerRing_chart_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z h3)⟩ hgR rfl rfl
    have e : Z.Qb ⟨g, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ = Y.Q ⟨g, hgu⟩ := Z.Qb_Q ⟨g, hgu⟩ _ rfl
    have e2 : P.1 ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hgR⟩ = j (Y.Q ⟨g, hgu⟩) := by rw [l, ← e]; rfl
    rw [← e2]; exact memC _
  have hK : ∀ (f : K) (f' : adjoinTuple K ![Y.u]), (f : Ω) = f' → j (Y.Q f') ∈ Mf := by
    intro f f' hff'
    obtain ⟨_, B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
    have hBR : ∀ x ∈ B, x ∈ X.C₁.R := fun x hx => by
      have : x ∈ centerLocalization (normValuation Ω) B := ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      rw [← hR] at this; exact this
    have hKu : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u] := fun x hx =>
      (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (MonomialElements.mem_of_mem_centerRing X.C₁ (hBR x hx))
    have ef : f' = ⟨g, hKu g hg⟩ / ⟨h, hKu h hh⟩ := Subtype.ext (by
      rw [← hff', hfe]; rfl)
    rw [ef, map_div₀, map_div₀]
    exact div_mem (jQ g (hBR g hg) _) (jQ h (hBR h hh) _)
  have hQ : ∀ f : adjoinTuple K ![Y.u], j (Y.Q f) ∈ Mf := by
    refine forall_apply_mem_of_adjoinTuple ((j : Ω →ₐ[k] Ω).comp Y.Q) Mf hK (fun i f' hf' => ?_)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu : Y.Q f' = Y.u := Y.Q_u f' (by simpa using hf')
    show j (Y.Q f') ∈ Mf
    rw [hu, show Y.u = allGaussVars Z 0 from rfl, hvars]; exact memX 0
  have hL : ∀ x, j (Z.Qb x) ∈ Mf := by
    refine forall_apply_mem_of_adjoinTuple ((j : Ω →ₐ[k] Ω).comp Z.Qb) Mf (fun f f' hff' => ?_) (fun i f' hf' => ?_)
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_Q f f' hff']; exact hQ f
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_b i f' hf', show Z.b i = allGaussVars Z i.succ from rfl, hvars]; exact memX _
  refine sup_le ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact hL z
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have l := hP.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl
    have e : P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ = a i := by rw [l]; exact hja i
    rw [← e]; exact memC _

theorem isGaussTuple_append_mul_of_liesOver (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : IsGenericParam Z P s) :
    IsGaussTuple (normValuation Ω) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)).val (Fin.append a fun i => s i * P.2 0) 1 := by
  have hGa : IsGaussTuple (normValuation Ω) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)).val a 1 := by
    have h := isGaussTuple_map_of_isometry Z.Qb.fieldRange (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z) j hj
    rwa [show (fun i => j (a i)) = a from funext hja] at h
  have hGs : IsGaussTuple (normValuation Ω) (adjoinTuple (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)) a).val (fun i => s i * P.2 0) 1 :=
    isGaussTuple_of_ring ((MonomialElements.evalThroughPoint P.1 P.2 : _ →ₐ[k] Ω) : _ →+* Ω) _
      (exists_eq_div_of_le_adjoin_range (MonomialElements.evalThroughPoint P.1 P.2) _ (adjoinTuple_map_le_adjoin_range_evalThroughPoint j hja P hP)) _ hs.2.1 (fun q d => hs.2.2 q d)
  have h := PushedFamilies.isGaussTuple_append hGa hGs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  rwa [e] at h

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GaussTupleAppend
